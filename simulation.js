// ============================================================
// Enhanced Ecosystem Simulation - JavaScript
// All features from Python version with improved web interface
// LIVE slider updates & expanded ranges
// ============================================================

// Constants
const GRID_W = 200;
const GRID_H = 200;
const TORUS = true;
const UPSCALE = 4;
const MAX_HISTORY = 500;

// Canvas setup
const canvas = document.getElementById('gameCanvas');
const ctx = canvas.getContext('2d');
const chartCanvas = document.getElementById('chartCanvas');
const chartCtx = chartCanvas.getContext('2d');

// Simulation state
let agents = [];
let plants = [];
let trailR = [];
let trailG = [];
let trailB = [];
let time = 0;
let paused = false;
let speedMultiplier = 1.0;
let lastReseedTick = -1000;

// Statistics tracking
let timeHistory = [];
let predatorHistory = [];
let preyHistory = [];

// Simulation parameters
let params = {
    // Environment
    plantBudProb: 0.02,
    plantEnergy: 3.0,
    initialPlantDensity: 0.05,
    // Reseeding
    autoReseedEnabled: true,
    reseedThreshold: 0.25,
    reseedTarget: 0.05,
    reseedCooldown: 100,
    // Trails & Visuals
    trailFollowProb: 0.1,
    trailDecay: 0.85,
    trailBlurSigma: 0.9,
    trailDeposit: 1.0,
    agentRadius: 4,
    blurSigmaDisplay: 0.8,
    // Evolution
    mutationStrength: 0.2,
    reproduceEnergy: 80,
    reproduceCost: 40,
    moveCost: 1.0,
    // Combat & Safety
    duelRadius: 1.0,
    transferRate: 1.0,
    newbornSafeTicks: 40,
    huntMinAge: 1,
    kinImmunityTicks: 800,
    kinRepulsionRadius: 6,
    // Simulation
    initialAgents: 120,
    populationCapFactor: 2.0,
    predBound: 0.5
};

// Neighbor offsets for 8-connectivity
const NEIGHBOR8 = [
    [-1,-1], [-1,0], [-1,1],
    [0,-1],          [0,1],
    [1,-1],  [1,0],  [1,1]
];

// Utility Functions
function wrap(v, n) {
    return ((v % n) + n) % n;
}
function inBounds(x, y) {
    return x >= 0 && x < GRID_W && y >= 0 && y < GRID_H;
}
function torusStep(x, y, dx, dy) {
    if (TORUS) return [wrap(x + dx, GRID_W), wrap(y + dy, GRID_H)];
    const nx = x + dx, ny = y + dy;
    if (inBounds(nx, ny)) return [nx, ny];
    return [x, y];
}
function torusDelta(ax, bx, size) {
    let d = (bx - ax) % size;
    if (d > size / 2) d -= size;
    if (d < -size / 2) d += size;
    return d;
}
function torusDistance(a, b) {
    const dx = torusDelta(a[0], b[0], GRID_W);
    const dy = torusDelta(a[1], b[1], GRID_H);
    return Math.sqrt(dx * dx + dy * dy);
}
function torusMidpoint(a, b) {
    const dx = torusDelta(a[0], b[0], GRID_W);
    const dy = torusDelta(a[1], b[1], GRID_H);
    const mx = wrap(a[0] + Math.round(dx / 2), GRID_W);
    const my = wrap(a[1] + Math.round(dy / 2), GRID_H);
    return [mx, my];
}
function randomStep() {
    return NEIGHBOR8[Math.floor(Math.random() * NEIGHBOR8.length)];
}
function stepToward(from, to) {
    const dx = torusDelta(from[0], to[0], GRID_W);
    const dy = torusDelta(from[1], to[1], GRID_H);
    const sx = dx === 0 ? 0 : (dx > 0 ? 1 : -1);
    const sy = dy === 0 ? 0 : (dy > 0 ? 1 : -1);
    return [sx, sy];
}
function gaussianBlur(matrix, sigma) {
    if (sigma <= 0.1) return matrix;
    const size = Math.ceil(sigma * 3) * 2 + 1;
    const kernel = [];
    const center = Math.floor(size / 2);
    let sum = 0;
    for (let i = 0; i < size; i++) {
        const x = i - center;
        const value = Math.exp(-(x * x) / (2 * sigma * sigma));
        kernel[i] = value;
        sum += value;
    }
    for (let i = 0; i < size; i++) kernel[i] /= sum;
    const temp = matrix.map(row => [...row]);
    for (let y = 0; y < GRID_H; y++) {
        for (let x = 0; x < GRID_W; x++) {
            let value = 0;
            for (let i = 0; i < size; i++) {
                const sx = TORUS ? wrap(x - center + i, GRID_W) : Math.max(0, Math.min(GRID_W - 1, x - center + i));
                value += matrix[y][sx] * kernel[i];
            }
            temp[y][x] = value;
        }
    }
    const result = temp.map(row => [...row]);
    for (let y = 0; y < GRID_H; y++) {
        for (let x = 0; x < GRID_W; x++) {
            let value = 0;
            for (let i = 0; i < size; i++) {
                const sy = TORUS ? wrap(y - center + i, GRID_H) : Math.max(0, Math.min(GRID_H - 1, y - center + i));
                value += temp[sy][x] * kernel[i];
            }
            result[y][x] = value;
        }
    }
    return result;
}

// Kin logic
function isKin(a, b) { return (b.parentId === a.id) || (a.parentId === b.id); }
function nearestKin(me) {
    let best = null, bestDist = Infinity;
    for (const other of agents) {
        if (other === me || other.energy <= 0) continue;
        if (!isKin(me, other)) continue;
        const dist = torusDistance([me.x, me.y], [other.x, other.y]);
        if (dist < bestDist) { best = other; bestDist = dist; }
    }
    return { kin: best, distance: bestDist };
}
function repulsionOverride(me, dx, dy) {
    const { kin, distance } = nearestKin(me);
    if (!kin || distance > params.kinRepulsionRadius) return [dx, dy];
    const [nx, ny] = torusStep(me.x, me.y, dx, dy);
    const distAfter = torusDistance([nx, ny], [kin.x, kin.y]);
    if (distAfter < distance) {
        const candidates = [...NEIGHBOR8, [0, 0]];
        let bestStep = [dx, dy], bestDist = distAfter;
        for (const [cdx, cdy] of candidates) {
            const [tx, ty] = torusStep(me.x, me.y, cdx, cdy);
            const d = torusDistance([tx, ty], [kin.x, kin.y]);
            if (d > bestDist) { bestDist = d; bestStep = [cdx, cdy]; }
        }
        return bestStep;
    }
    return [dx, dy];
}

// Agent Class
class Agent {
    constructor(x, y, traits = null, energy = 40, parentId = null, birthTick = 0) {
        this.x = Math.floor(x);
        this.y = Math.floor(y);
        this.energy = energy;
        this.id = Agent.nextId++;
        this.parentId = parentId;
        this.birthTick = birthTick;
        this.age = 0;
        this.duel = null;
        if (traits === null) {
            this.traits = {
                vision: Math.max(3, Math.min(15, 8 + (Math.random() - 0.5) * 4.4)),
                efficiency: Math.max(0.5, Math.min(1.5, 1 + (Math.random() - 0.5) * 0.4)),
                wander: Math.max(0, Math.min(1, 0.4 + (Math.random() - 0.5) * 0.5)),
                chase: Math.max(0, Math.min(1, Math.random()))
            };
        } else {
            this.traits = { ...traits };
        }
    }
    get predation() { return 1.0 - this.traits.chase; }
    traitCost() {
        const v = this.traits.vision, e = this.traits.efficiency;
        return 0.05 + 0.004 * Math.pow(v, 1.6) + 0.02 * Math.max(0, e - 1);
    }
    mutateTraits(rate = params.mutationStrength) {
        return {
            vision: Math.max(3, Math.min(15, this.traits.vision + (Math.random() - 0.5) * rate * 20)),
            efficiency: Math.max(0.5, Math.min(1.5, this.traits.efficiency + (Math.random() - 0.5) * rate * 0.4)),
            wander: Math.max(0, Math.min(1, this.traits.wander + (Math.random() - 0.5) * rate)),
            chase: Math.max(0, Math.min(1, this.traits.chase + (Math.random() - 0.5) * rate))
        };
    }
    getColor() {
        const pred = this.predation;
        return { r: Math.floor(pred * 255), g: 64, b: Math.floor((1 - pred) * 255) };
    }
}
Agent.nextId = 0;

// Plants
function initPlants() {
    return Array(GRID_H).fill().map(() => Array(GRID_W).fill().map(() => Math.random() < params.initialPlantDensity));
}
function tickPlants() {
    const newPlants = plants.map(row => [...row]);
    for (let y = 0; y < GRID_H; y++) {
        for (let x = 0; x < GRID_W; x++) {
            if (plants[y][x] && Math.random() < params.plantBudProb) {
                const nx = TORUS ? wrap(x + 1, GRID_W) : Math.min(x + 1, GRID_W - 1);
                if (!plants[y][nx]) newPlants[y][nx] = true;
            }
        }
    }
    plants = newPlants;
}
function maybeReseedPlants() {
    if (!params.autoReseedEnabled) return;
    const totalCells = GRID_W * GRID_H;
    const plantCount = plants.flat().filter(p => p).length;
    const coverage = plantCount / totalCells;
    if (coverage < params.reseedThreshold && (time - lastReseedTick) >= params.reseedCooldown) {
        const targetCount = Math.floor(params.reseedTarget * totalCells);
        const need = Math.max(0, targetCount - plantCount);
        if (need > 0) {
            const emptyCells = [];
            for (let y = 0; y < GRID_H; y++) for (let x = 0; x < GRID_W; x++) if (!plants[y][x]) emptyCells.push([y, x]);
            if (emptyCells.length > 0) {
                const toReseed = Math.min(need, emptyCells.length);
                for (let i = 0; i < toReseed; i++) {
                    const randomIndex = Math.floor(Math.random() * emptyCells.length);
                    const [y, x] = emptyCells.splice(randomIndex, 1)[0];
                    plants[y][x] = true;
                }
                lastReseedTick = time;
            }
        }
    }
}
function manualReseed() {
    const totalCells = GRID_W * GRID_H;
    const plantCount = plants.flat().filter(p => p).length;
    const targetCount = Math.floor(params.reseedTarget * totalCells);
    const need = Math.max(0, targetCount - plantCount);
    if (need > 0) {
        const emptyCells = [];
        for (let y = 0; y < GRID_H; y++) for (let x = 0; x < GRID_W; x++) if (!plants[y][x]) emptyCells.push([y, x]);
        if (emptyCells.length > 0) {
            const toReseed = Math.min(need, emptyCells.length);
            for (let i = 0; i < toReseed; i++) {
                const randomIndex = Math.floor(Math.random() * emptyCells.length);
                const [y, x] = emptyCells.splice(randomIndex, 1)[0];
                plants[y][x] = true;
            }
        }
    }
}

// Perception
function findNearestPlant(x, y, vision) {
    const r = Math.floor(vision); let best = null, bestDist = Infinity;
    for (let dy = -r; dy <= r; dy++) {
        for (let dx = -r; dx <= r; dx++) {
            if (dx === 0 && dy === 0) continue;
            const tx = TORUS ? wrap(x + dx, GRID_W) : x + dx, ty = TORUS ? wrap(y + dy, GRID_H) : y + dy;
            if (!TORUS && !inBounds(tx, ty)) continue;
            if (plants[ty][tx]) {
                let actualDx = TORUS ? Math.min(Math.abs(dx), GRID_W - Math.abs(dx)) : Math.abs(dx);
                let actualDy = TORUS ? Math.min(Math.abs(dy), GRID_H - Math.abs(dy)) : Math.abs(dy);
                const dist = Math.sqrt(actualDx * actualDx + actualDy * actualDy);
                if (dist < bestDist) { bestDist = dist; best = [Math.sign(dx), Math.sign(dy)]; }
            }
        }
    }
    return { step: best || [0, 0], found: best !== null };
}
function canHunt(attacker, victim) {
    if (attacker.energy <= 0 || victim.energy <= 0) return false;
    if (attacker.age < params.huntMinAge) return false;
    if ((time - victim.birthTick) < params.newbornSafeTicks) return false;
    if (victim.parentId === attacker.id || attacker.parentId === victim.id) {
        if ((time - Math.min(victim.birthTick, attacker.birthTick)) < params.kinImmunityTicks) return false;
    }
    return true;
}
function findNearestPrey(agentIdx, vision) {
    const agent = agents[agentIdx], r = Math.floor(vision);
    let best = null, bestDist = Infinity, bestIdx = -1;
    for (let i = 0; i < agents.length; i++) {
        if (i === agentIdx || agents[i].energy <= 0) continue;
        const other = agents[i];
        if (!canHunt(agent, other)) continue;
        const dx = torusDelta(agent.x, other.x, GRID_W), dy = torusDelta(agent.y, other.y, GRID_H);
        if (Math.abs(dx) <= r && Math.abs(dy) <= r) {
            const dist = Math.sqrt(dx * dx + dy * dy);
            if (dist < bestDist) { bestDist = dist; bestIdx = i; best = [Math.sign(dx), Math.sign(dy)]; }
        }
    }
    return { step: best || [0, 0], targetIdx: bestIdx, found: best !== null };
}
function bestTrailStep(x, y, trailMag) {
    const values = [];
    for (const [dx, dy] of NEIGHBOR8) {
        const tx = TORUS ? wrap(x + dx, GRID_W) : x + dx, ty = TORUS ? wrap(y + dy, GRID_H) : y + dy;
        if (!TORUS && !inBounds(tx, ty)) continue;
        values.push({ value: trailMag[ty][tx], step: [dx, dy] });
    }
    if (values.length === 0) return randomStep();
    const maxValue = Math.max(...values.map(v => v.value));
    const candidates = values.filter(v => v.value === maxValue);
    return candidates[Math.floor(Math.random() * candidates.length)].step;
}

// Main Simulation Logic
function initSimulation() {
    Agent.nextId = 0;
    agents = [];
    time = 0;
    lastReseedTick = -1000;
    timeHistory = [];
    predatorHistory = [];
    preyHistory = [];
    for (let i = 0; i < params.initialAgents; i++) {
        agents.push(new Agent(Math.floor(Math.random() * GRID_W), Math.floor(Math.random() * GRID_H)));
    }
    plants = initPlants();
    trailR = Array(GRID_H).fill().map(() => Array(GRID_W).fill(0));
    trailG = Array(GRID_H).fill().map(() => Array(GRID_W).fill(0));
    trailB = Array(GRID_H).fill().map(() => Array(GRID_W).fill(0));
}

function simulationStep() {
    if (paused) return;
    time++;
    agents.forEach(agent => { if (agent.energy > 0) agent.age++; });
    // Duels
    const processed = new Set();
    for (let i = 0; i < agents.length; i++) {
        const a = agents[i];
        if (a.energy <= 0 || !a.duel || a.duel.phase !== 2 || processed.has(i)) continue;
        const j = a.duel.partner;
        if (j === null || j >= agents.length) { a.duel = null; continue; }
        const b = agents[j];
        if (b.energy <= 0 || !b.duel || b.duel.partner !== i) { a.duel = null; continue; }
        if (a.energy >= b.energy) {
            const gain = params.transferRate * b.energy;
            a.energy += gain; b.energy = -1000;
        } else {
            const gain = params.transferRate * a.energy;
            b.energy += gain; a.energy = -1000;
        }
        a.duel = null; b.duel = null; processed.add(i); processed.add(j);
    }
    tickPlants(); maybeReseedPlants();
    // Trail decay & blur
    for (let y = 0; y < GRID_H; y++) for (let x = 0; x < GRID_W; x++) {
        trailR[y][x] *= params.trailDecay;
        trailG[y][x] *= params.trailDecay;
        trailB[y][x] *= params.trailDecay;
    }
    trailR = gaussianBlur(trailR, params.trailBlurSigma);
    trailG = gaussianBlur(trailG, params.trailBlurSigma);
    trailB = gaussianBlur(trailB, params.trailBlurSigma);
    const trailMag = Array(GRID_H).fill().map((_, y) => Array(GRID_W).fill().map((_, x) => trailR[y][x] + trailG[y][x] + trailB[y][x]));
    const trailBlurMove = gaussianBlur(trailMag, 0.5);
    const newAgents = [], aliveAgents = [], intents = [], hunters = [];
    // Intent selection
    for (let i = 0; i < agents.length; i++) {
        const a = agents[i];
        if (a.energy <= 0) { intents.push({ type: "dead", step: [0, 0], target: null }); continue; }
        if (a.duel && a.duel.phase === 1) {
            const step = stepToward([a.x, a.y], [a.duel.mx, a.duel.my]);
            intents.push({ type: "duel_move", step, target: null }); continue;
        }
        const preyResult = findNearestPrey(i, a.traits.vision);
        const plantResult = findNearestPlant(a.x, a.y, a.traits.vision);
        if (plantResult.found && Math.random() < a.traits.chase) {
            intents.push({ type: "plant", step: plantResult.step, target: null });
        } else if (preyResult.found && Math.random() < a.predation) {
            intents.push({ type: "hunt", step: preyResult.step, target: preyResult.targetIdx }); hunters.push(i);
        } else if (Math.random() < params.trailFollowProb) {
            const step = bestTrailStep(a.x, a.y, trailBlurMove);
            intents.push({ type: "trail", step, target: null });
        } else {
            intents.push({ type: "wander", step: randomStep(), target: null });
        }
    }
    // Immediate predation
    for (const i of hunters) {
        const a = agents[i];
        if (a.energy <= 0 || intents[i].type !== "hunt") continue;
        let closestPrey = null, bestDist = Infinity;
        for (let j = 0; j < agents.length; j++) {
            if (j === i || agents[j].energy <= 0) continue;
            if (intents[j].type === "hunt" || intents[j].type === "duel_move") continue;
            if (!canHunt(a, agents[j])) continue;
            const dist = torusDistance([a.x, a.y], [agents[j].x, agents[j].y]);
            if (dist <= params.duelRadius && dist < bestDist) { closestPrey = j; bestDist = dist; }
        }
        if (closestPrey !== null) {
            const gain = params.transferRate * agents[closestPrey].energy;
            a.energy += gain; agents[closestPrey].energy = -1000;
        }
    }
    // Pair mutual hunters for duels
    const paired = new Set();
    for (const i of hunters) {
        if (paired.has(i) || agents[i].energy <= 0 || intents[i].type !== "hunt") continue;
        let bestJ = null, bestDist = Infinity;
        for (const j of hunters) {
            if (j === i || paired.has(j) || agents[j].energy <= 0 || intents[j].type !== "hunt") continue;
            if (!canHunt(agents[i], agents[j]) || !canHunt(agents[j], agents[i])) continue;
            const dist = torusDistance([agents[i].x, agents[i].y], [agents[j].x, agents[j].y]);
            if (dist <= params.duelRadius && dist < bestDist) { bestDist = dist; bestJ = j; }
        }
        if (bestJ !== null) {
            const [mx, my] = torusMidpoint([agents[i].x, agents[i].y], [agents[bestJ].x, agents[bestJ].y]);
            agents[i].duel = { partner: bestJ, phase: 1, mx, my };
            agents[bestJ].duel = { partner: i, phase: 1, mx, my };
            paired.add(i); paired.add(bestJ);
            intents[i] = { type: "duel_move", step: stepToward([agents[i].x, agents[i].y], [mx, my]), target: null };
            intents[bestJ] = { type: "duel_move", step: stepToward([agents[bestJ].x, agents[bestJ].y], [mx, my]), target: null };
        }
    }
    // Execute moves, costs, births
    const populationCap = Math.floor(params.populationCapFactor * params.initialAgents);
    const canReproduceNow = agents.length < populationCap;
    for (let i = 0; i < agents.length; i++) {
        const a = agents[i];
        if (a.energy <= 0) continue;
        let { step } = intents[i];
        const { type } = intents[i];
        if (type !== "duel_move" && type !== "dead" && Math.random() < (a.traits.wander * 0.3)) {
            step = randomStep();
        }
        if (type !== "duel_move") {
            step = repulsionOverride(a, step[0], step[1]);
        }
        const [newX, newY] = torusStep(a.x, a.y, step[0], step[1]);
        a.x = newX; a.y = newY;
        if (a.duel && a.duel.phase === 1) { a.duel.phase = 2; }
        // Trails
        const chase = a.traits.chase;
        trailR[a.y][a.x] += params.trailDeposit * chase;
        trailG[a.y][a.x] += params.trailDeposit * 0.2;
        trailB[a.y][a.x] += params.trailDeposit * (1 - chase);
        // Eat plant
        if (plants[a.y][a.x]) {
            plants[a.y][a.x] = false;
            a.energy += params.plantEnergy * a.traits.efficiency;
        }
        // Costs
        a.energy -= params.moveCost;
        a.energy -= a.traitCost();
        // Reproduce
        if (canReproduceNow && a.energy >= params.reproduceEnergy) {
            const projected = agents.filter(ag => ag.energy > 0).length + newAgents.length + 1;
            if (projected <= populationCap) {
                a.energy -= params.reproduceCost;
                const [childDx, childDy] = randomStep();
                const [childX, childY] = torusStep(a.x, a.y, childDx, childDy);
                const mutatedTraits = a.mutateTraits();
                const child = new Agent(childX, childY, mutatedTraits, params.reproduceCost, a.id, time);
                newAgents.push(child);
            }
        }
        if (a.energy > 0) aliveAgents.push(a);
    }
    agents = [...aliveAgents, ...newAgents];
    // Statistics/UI
    const predators = agents.filter(a => a.energy > 0 && a.predation > params.predBound).length;
    const prey = agents.filter(a => a.energy > 0 && a.predation <= params.predBound).length;
    const plantCount = plants.flat().filter(p => p).length;
    const plantCoverage = (plantCount / (GRID_W * GRID_H)) * 100;
    timeHistory.push(time); predatorHistory.push(predators); preyHistory.push(prey);
    if (timeHistory.length > MAX_HISTORY) {
        timeHistory.shift(); predatorHistory.shift(); preyHistory.shift();
    }
    const livingAgents = agents.filter(a => a.energy > 0);
    const meanChase = livingAgents.length > 0 ? livingAgents.reduce((sum, a) => sum + a.traits.chase, 0) / livingAgents.length : 0;
    const meanPredation = 1.0 - meanChase;
    updateStats(predators, prey, plantCount, agents.length, plantCoverage, meanChase, meanPredation);
    render();
    updateChart();
}

// --- Rendering ---
function render() {
    ctx.clearRect(0, 0, canvas.width, canvas.height);
    const scale = canvas.width / GRID_W;
    // Plants
    ctx.fillStyle = '#00ff44';
    for (let y = 0; y < GRID_H; y++) {
        for (let x = 0; x < GRID_W; x++) {
            if (plants[y][x]) ctx.fillRect(x * scale, y * scale, scale, scale);
        }
    }
    // Trails
    for (let y = 0; y < GRID_H; y++) {
        for (let x = 0; x < GRID_W; x++) {
            const r = Math.min(255, trailR[y][x] * 255);
            const g = Math.min(255, trailG[y][x] * 255);
            const b = Math.min(255, trailB[y][x] * 255);
            if (r > 5 || g > 5 || b > 5) {
                ctx.fillStyle = `rgba(${r}, ${g}, ${b}, 0.5)`;
                ctx.fillRect(x * scale, y * scale, scale, scale);
            }
        }
    }
    // Agents
    agents.forEach(agent => {
        if (agent.energy <= 0) return;
        const color = agent.getColor();
        ctx.beginPath();
        ctx.arc(
            (agent.x + 0.5) * scale,
            (agent.y + 0.5) * scale,
            scale * (params.agentRadius / 6),
            0, 2 * Math.PI
        );
        ctx.closePath();
        ctx.fillStyle = `rgb(${color.r},${color.g},${color.b})`;
        ctx.shadowColor = `rgba(${color.r},${color.g},${color.b},0.5)`;
        ctx.shadowBlur = 8;
        ctx.fill();
        ctx.shadowBlur = 0;
    });
}

// --- Statistics UI ---
function updateStats(predators, prey, plantCount, totalPop, plantCoverage, meanChase, meanPredation) {
    document.getElementById('predatorCount').textContent = predators;
    document.getElementById('preyCount').textContent = prey;
    document.getElementById('plantCount').textContent = plantCount;
    document.getElementById('totalPop').textContent = totalPop;
    document.getElementById('timeDisplay').textContent = time;
    document.getElementById('speedDisplay').textContent = speedMultiplier.toFixed(1) + 'x';
    document.getElementById('statusDisplay').textContent = paused ? 'Paused' : 'Running';
    document.getElementById('plantCoverage').textContent = plantCoverage.toFixed(1) + '%';
    document.getElementById('meanChase').textContent = meanChase.toFixed(2);
    document.getElementById('meanPredation').textContent = meanPredation.toFixed(2);
}

// --- Chart ---
function updateChart() {
    chartCtx.clearRect(0, 0, chartCanvas.width, chartCanvas.height);
    if (timeHistory.length < 2) return;
    const maxVal = Math.max(...predatorHistory, ...preyHistory, 10);
    const scaleX = chartCanvas.width / Math.max(timeHistory.length - 1, 1);
    const scaleY = chartCanvas.height / maxVal;
    // Predator line
    chartCtx.strokeStyle = '#ff6b6b';
    chartCtx.lineWidth = 2;
    chartCtx.beginPath();
    for (let i = 0; i < predatorHistory.length; i++) {
        const x = i * scaleX, y = chartCanvas.height - predatorHistory[i] * scaleY;
        if (i === 0) chartCtx.moveTo(x, y);
        else chartCtx.lineTo(x, y);
    }
    chartCtx.stroke();
    // Prey line
    chartCtx.strokeStyle = '#4ecdc4';
    chartCtx.beginPath();
    for (let i = 0; i < preyHistory.length; i++) {
        const x = i * scaleX, y = chartCanvas.height - preyHistory[i] * scaleY;
        if (i === 0) chartCtx.moveTo(x, y);
        else chartCtx.lineTo(x, y);
    }
    chartCtx.stroke();
}

// --- Controls ---
function togglePause() {
    paused = !paused;
    document.getElementById('pauseBtn').textContent = paused ? 'Resume (Space)' : 'Pause (Space)';
}
function resetSimulation() {
    const sliderIds = [
        'plantGrowth', 'plantEnergy', 'initialPlantDensity', 'trailFollow', 'trailDecay', 'trailBlurSigma', 'trailDeposit',
        'agentRadius', 'blurSigmaDisplay', 'mutationRate', 'reproduceEnergy', 'reproduceCost', 'moveCost',
        'combatRange', 'energyTransfer', 'newbornSafeTicks', 'huntMinAge', 'kinImmunityTicks', 'kinRepulsionRadius',
        'populationSize', 'populationCapFactor', 'predBound', 'reseedThreshold', 'reseedTarget', 'reseedCooldown'
    ];
    sliderIds.forEach(id => {
        const el = document.getElementById(id);
        if (!el) return;
        let val = el.value;
        if (id.includes('populationSize') || id.includes('kinImmunityTicks') || id.includes('newbornSafeTicks') || id.includes('agentRadius')) val = parseInt(val);
        else val = parseFloat(val);
        if (id === 'autoReseedEnabled') params[id] = el.checked;
        else params[id] = val;
    });
    params.autoReseedEnabled = document.getElementById('autoReseedEnabled')?.checked ?? true;
    initSimulation();
}
function changeSpeed(direction) {
    if (direction > 0) speedMultiplier = Math.min(5, speedMultiplier * 1.2);
    else speedMultiplier = Math.max(0.2, speedMultiplier / 1.2);
}
document.addEventListener('keydown', (e) => {
    switch(e.key.toLowerCase()) {
        case ' ':
            e.preventDefault(); togglePause(); break;
        case 'r':
            resetSimulation(); break;
        case '+':
        case '=':
            changeSpeed(1); break;
        case '-':
            changeSpeed(-1); break;
        case 'p':
            manualReseed(); break;
    }
});

// --- Sliders with LIVE update ---
function setupSliders() {
    const sliderIds = [
        'plantGrowth', 'plantEnergy', 'initialPlantDensity', 'trailFollow', 'trailDecay', 'trailBlurSigma', 'trailDeposit',
        'agentRadius', 'blurSigmaDisplay', 'mutationRate', 'reproduceEnergy', 'reproduceCost', 'moveCost',
        'combatRange', 'energyTransfer', 'newbornSafeTicks', 'huntMinAge', 'kinImmunityTicks', 'kinRepulsionRadius',
        'populationSize', 'populationCapFactor', 'predBound', 'reseedThreshold', 'reseedTarget', 'reseedCooldown'
    ];
    sliderIds.forEach(id => {
        const el = document.getElementById(id);
        if (!el) return;
        const valueDisplay = el.nextElementSibling;
        el.addEventListener('input', (e) => {
            let v = el.value;
            if (id.includes('populationSize') || id.includes('kinImmunityTicks') || id.includes('newbornSafeTicks') || id.includes('agentRadius')) v = parseInt(v);
            else v = parseFloat(v);
            valueDisplay.textContent = id.includes('Threshold') || id.includes('Target') ? (v*100).toFixed(1)+'%' : v.toFixed(2);
            params[id] = v;
            // For live update: if population size changed, prompt reset
            if (id === 'populationSize' || id === 'initialPlantDensity') return;
        });
    });
    // Checkbox for autoReseedEnabled
    const autoReseed = document.getElementById('autoReseedEnabled');
    if (autoReseed) {
        autoReseed.addEventListener('change', (e) => {
            params.autoReseedEnabled = autoReseed.checked;
        });
    }
}

// --- Animation Loop ---
let lastFrameTime = 0;
function animate(currentTime) {
    const frameInterval = Math.max(16, 50 / speedMultiplier);
    if (currentTime - lastFrameTime >= frameInterval) {
        simulationStep();
        lastFrameTime = currentTime;
    }
    requestAnimationFrame(animate);
}

// --- Initialization ---
document.addEventListener('DOMContentLoaded', () => {
    setupSliders();
    initSimulation();
    requestAnimationFrame(animate);
});