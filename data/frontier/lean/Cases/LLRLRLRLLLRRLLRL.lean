import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLRLLLRRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1,-646,14,7⟩,0x3600f8f9fffffffffcfff3ff0,⟨[.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 618207636
def period : Nat := 232

def a0 : Packed := ⟨(10,-640),.south,0x40700000000000000000000000004070000000e0a0a0b080000000205050505090f0b050402000000020202060706080804010000000000000002030302020200000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(2,-642),.north,0x50800000000000000000000000006090000000e0a0b0d0900000002060706060a0f0b080703010000020202080b09090906020101000000000205080703030200000000000000020202020000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(8,-646),.south,0x50800000000000000000000000006090000000f0b0c0f0a00000002060706060b110e0b0b070200000202020a0e0a0a0b080403020000000002080d0903030200000000000000020305060200000000000000000000000002020000000000⟩
def a192 : Packed := ⟨(8,-644),.north,0x50800000000000000000000020307090000000f0b0c0f0a00000306070706060b110e0b0b070200030603020a0e0a0a0b080403020002030203080e0b05040200000000000003060608080401000000000000000203030202020000000000⟩
def a232 : Packed := ⟨(12,-642),.south,0x20200050800000000000000000002050407090000000f0b0c0f0a00000407070706060b110e0b0b070200040703030b0e0a0a0b080403020205050505090f0b05040200000002020206070608080401000000000000000203030202020000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLRLLLRRLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLLLRRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLRLLLRRLLRL.blank_if_entry
