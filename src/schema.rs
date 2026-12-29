use crate::bits::Bits;
use crate::graph::Graph;

/// Minimal orthogonal graph domain record matching ARCHITECTURE.md.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GraphDomain {
    pub hyper: bool,
    pub directed: bool,
    pub loops: bool,
    pub parallel: bool,
    pub edge_data: EdgeDataKind,
    pub vertex_labels: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EdgeDataKind {
    None,
    WeightInt { min: Option<i64>, max: Option<i64> },
    Sign,
    Color { k: usize },
}

impl GraphDomain {
    pub fn simple() -> Self {
        Self {
            hyper: false,
            directed: false,
            loops: false,
            parallel: false,
            edge_data: EdgeDataKind::None,
            vertex_labels: false,
        }
    }
}

/// Core MVP property constraints for the unified generative engine.
#[derive(Clone, Debug, Default)]
pub struct Spec {
    pub n: usize,
    pub m: Option<usize>,
    pub regular: Option<usize>,
    pub degree_seq: Option<Vec<usize>>,
    pub connected: bool,
    pub min_vertex_conn: Option<usize>,
    pub bridgeless: bool,
    pub bipartite: bool,
    pub planar: bool,
    /// Largest number of planar graphs that the graph may be a union of.
    pub max_thickness: Option<usize>,
    /// Lengths of cycles that the graph must not have.
    pub no_cycles: Vec<usize>,
    /// Moving every vertex one step along its block of this many consecutive vertices is a symmetry.
    pub rotation: Option<usize>,
    pub triangle_free: bool,
    pub min_girth: Option<usize>,
    pub max_diameter: Option<usize>,
    pub exact_diameter: Option<usize>,
    pub max_degree: Option<usize>,
    pub min_degree: Option<usize>,
    pub hamiltonian: Option<bool>,
    pub max_clique: Option<usize>,
    pub exact_clique: Option<usize>,
    pub max_indep: Option<usize>,
    pub exact_indep: Option<usize>,
    pub max_chromatic: Option<usize>,
    pub exact_chromatic: Option<usize>,
    pub exact_chromatic_index: Option<usize>,
    pub min_spectral_gap: Option<f64>,
    pub max_degeneracy: Option<usize>,
    pub max_domination: Option<usize>,
    /// Further requirements as formulas over registered properties, such as `num_noncritical_edges == 0`.
    /// They must be valid.
    pub formulas: Vec<String>,
}

#[derive(Clone, Debug)]
pub struct Certificate {
    pub property: String,
    pub satisfied: bool,
    pub evidence: String,
}

#[derive(Clone, Debug)]
pub enum SearchResult<B: Bits = u128> {
    Found {
        graph: Graph<B>,
        certificates: Vec<Certificate>,
    },
    Unsat {
        reason: String,
        conflicting: Vec<String>,
        derivation: Vec<String>,
    },
    BudgetExhausted {
        iterations: usize,
        best_graph: Option<Graph<B>>,
        best_energy: f64,
        violated: Vec<String>,
    },
}
