import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRLLRLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨304,234,10,9⟩,0x3f8ff3fefffff7fc3f01c03,⟨[.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 356490195
def period : Nat := 412

def a0 : Packed := ⟨(304,235),.east,0x3030303000000000003060f0f060300000000030b050c030703030000030b010900050d0b000000000b040d040c030000000000000000080f0000000000000000030c⟩
def a64 : Packed := ⟨(310,239),.east,0x60603030000000000060c1310070300000000060e060d040a05030000030b010902090f0b000000000b040f080e0300000000000000030c110000000000000000050e⟩
def a128 : Packed := ⟨(310,239),.west,0x3030303000000000003060c0c060300000000030a1016100703000000030a0f060d040a05030003060b010902090f0b000000000b040f080e0300000000000000030c110000000000000000050e⟩
def a192 : Packed := ⟨(306,237),.west,0x3030303000000000003060f0f060300000000030a141c130703000000030a100910050b06030003060b030c060b110d000000000d07120b110500000000000000050e110000000000000000050e⟩
def a256 : Packed := ⟨(310,241),.west,0x3030000000000000000030a0603030000000000060d1310070300000000060d151d140a05000000030a100912090d06030003060b030e080c110d000000000d07130c110500000000000000050e110000000000000000050e⟩
def a320 : Packed := ⟨(310,241),.west,0x3030303000000000003060d0c060300000000030b1317100703000000030b11171d140a05000003060b110912090d06030003060b030e080c110d000000000d07130c110500000000000000050e110000000000000000050e⟩
def a384 : Packed := ⟨(306,239),.west,0x3030303000000000003060f0f060300000000030b151c130703030300030b111920150d0a030003060b140d140c0f06030003060e0810080c110d000000000e08130c110500000000000000050e110000000000000000050e⟩
def a412 : Packed := ⟨(306,237),.east,0x3030303000000000003060f0f060300000000030b151c130703030300030b111920150d0b060303060b140d140c130d060003060e0810080f150d000000000e08130c110500000000000000050e110000000000000000050e⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a412 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a412 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append (Zone.Leg.append part192 part256) (Zone.Leg.append part320 part384)))
theorem closes : band.checked a0 a412 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRLLRLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLLRLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLLRLLLLLR.blank_if_entry
