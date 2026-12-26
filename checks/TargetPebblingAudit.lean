import CoreGraph
import Balance
import Miss
import Legal
import Split
import Lower
import Road
import SplitTarget
import Site
import Ends
import Upper
import Final

/-! Type and axiom audit of all 60 public theorems in the original modules. -/

-- CoreGraph.lean (2 theorems)
#check @TP.Adj.ne
#print axioms TP.Adj.ne
#check @TP.Adj.symm
#print axioms TP.Adj.symm

-- Balance.lean (1 theorem)
#check @TP.balance
#print axioms TP.balance

-- Miss.lean (1 theorem)
#check @TP.miss
#print axioms TP.miss

-- Legal.lean (6 theorems)
#check @TP.token_self
#print axioms TP.token_self
#check @TP.Can.mono
#print axioms TP.Can.mono
#check @TP.Steps.trans
#print axioms TP.Steps.trans
#check @TP.Steps.frame
#print axioms TP.Steps.frame
#check @TP.Can.steps
#print axioms TP.Can.steps
#check @TP.solves_pair
#print axioms TP.solves_pair

-- Split.lean (3 theorems)
#check @TP.taking
#print axioms TP.taking
#check @TP.size_add
#print axioms TP.size_add
#check @TP.splitBoard
#print axioms TP.splitBoard

-- Lower.lean (1 theorem)
#check @TP.lower
#print axioms TP.lower

-- Road.lean (12 theorems)
#check @TP.packet_split
#print axioms TP.packet_split
#check @TP.packets_le
#print axioms TP.packets_le
#check @TP.packets_add
#print axioms TP.packets_add
#check @TP.vertex_count
#print axioms TP.vertex_count
#check @TP.budget
#print axioms TP.budget
#check @TP.two_packets
#print axioms TP.two_packets
#check @TP.four_packets
#print axioms TP.four_packets
#check @TP.Hop.refl
#print axioms TP.Hop.refl
#check @TP.Hop.move
#print axioms TP.Hop.move
#check @TP.Hop.pair
#print axioms TP.Hop.pair
#check @TP.Hop.four
#print axioms TP.Hop.four
#check @TP.road
#print axioms TP.road

-- SplitTarget.lean (1 theorem)
#check @TP.split_target
#print axioms TP.split_target

-- Site.lean (1 theorem)
#check @TP.site_one
#print axioms TP.site_one

-- Ends.lean (4 theorems)
#check @TP.bottom_one
#print axioms TP.bottom_one
#check @TP.top_one
#print axioms TP.top_one
#check @TP.top_two
#print axioms TP.top_two
#check @TP.bottom_two
#print axioms TP.bottom_two

-- Upper.lean (1 theorem)
#check @TP.upper
#print axioms TP.upper

-- Final.lean (27 theorems)
#check @TP.graph_order
#print axioms TP.graph_order
#check @TP.size_bad
#print axioms TP.size_bad
#check @TP.size_token
#print axioms TP.size_token
#check @TP.connected
#print axioms TP.connected
#check @TP.size_demand
#print axioms TP.size_demand
#check @TP.support_demand
#print axioms TP.support_demand
#check @TP.bad_fails
#print axioms TP.bad_fails
#check @TP.Solves.more
#print axioms TP.Solves.more
#check @TP.threshold_exact
#print axioms TP.threshold_exact
#check @TP.size_stack
#print axioms TP.size_stack
#check @TP.stack_two
#print axioms TP.stack_two
#check @TP.target_min
#print axioms TP.target_min
#check @TP.pebbling_min
#print axioms TP.pebbling_min
#check @TP.arbitrary_min
#print axioms TP.arbitrary_min
#check @TP.finite_threshold
#print axioms TP.finite_threshold
#check @TP.target_spec
#print axioms TP.target_spec
#check @TP.pebbling_spec
#print axioms TP.pebbling_spec
#check @TP.arbitrary_spec
#print axioms TP.arbitrary_spec
#check @TP.two_upper
#print axioms TP.two_upper
#check @TP.split_lower
#print axioms TP.split_lower
#check @TP.target_gap
#print axioms TP.target_gap
#check @TP.weak_target_false
#print axioms TP.weak_target_false
#check @TP.strong_target_false
#print axioms TP.strong_target_false
#check @TP.original_gap
#print axioms TP.original_gap
#check @TP.stack_maximum
#print axioms TP.stack_maximum
#check @TP.hurlbert_seddiq_counterexample
#print axioms TP.hurlbert_seddiq_counterexample
#check @TP.counterexample
#print axioms TP.counterexample
