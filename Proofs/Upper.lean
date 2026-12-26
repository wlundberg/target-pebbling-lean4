import Ends
import Site

namespace TP

/-- All 914 possible destinations, every initial configuration. -/
theorem upper (C : Board) (h : 134400 ≤ size C) (r : V) :
    Solves C (token r + token r) := by
  rcases r with s | (⟨j,l⟩ | b)
  · exact bottom_two C h s
  · obtain ⟨F,le,hF⟩ := four_packets h
    obtain ⟨A,B,e,hA,hB⟩ := packet_split F (2^14) hF
    refine solves_pair.mpr ⟨_,_,?_,site_one j l A hA,site_one j l B hB⟩
    rw [packets_add,e]
    exact le
  · exact top_two C h b

end TP
#print axioms TP.upper
