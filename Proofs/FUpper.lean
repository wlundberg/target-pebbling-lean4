import FEnds
import FSite

namespace FP

variable {n : ℕ} {r : Bool}

/-- Both label systems, all lengths, all destinations and every initial configuration. -/
theorem upper (C : Board n r) (h : cap n r ≤ size C) (v : V n r) :
    Solves C (token v + token v) := by
  rcases v with s | (⟨j,l⟩ | b)
  · exact bottom_two C h s
  · obtain ⟨F,le,hF⟩ := four_packets h
    obtain ⟨A,B,e,hA,hB⟩ := packet_split F (2^n) hF
    refine solves_pair.mpr ⟨_,_,?_,site_one j l A hA,site_one j l B hB⟩
    rw [packets_add,e]
    exact le
  · exact top_two C h b

end FP
#print axioms FP.upper
