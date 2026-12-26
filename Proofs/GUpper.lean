import GEnds
import GSite

namespace GP

variable {n : ℕ}

/-- Two deliveries to any vertex, for every lane length and initial configuration. -/
theorem upper (C : Board n) (h : cap n ≤ size C) (v : V n) :
    Solves C (token v + token v) := by
  rcases v with s | (⟨j,l⟩ | b)
  · exact bottom_two C h s
  · obtain ⟨F,le,hF⟩ := lane_packets h
    obtain ⟨A,B,e,hA,hB⟩ := packet_split F (2^n) hF
    refine solves_pair.mpr ⟨_,_,?_,site_one j l A hA,site_one j l B hB⟩
    rw [packets_add,e]
    exact le
  · exact top_two C h b

end GP
#print axioms GP.upper
