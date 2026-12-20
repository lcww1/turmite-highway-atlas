import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLLRLRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-240,547,11,9⟩,0x1ffffffffffffffffeffe7806,⟨[.left,.left,.right,.left,.right,.right,.left,.left,.right,.left,.right,.left,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 568612604
def period : Nat := 232

def a0 : Packed := ⟨(-234,548),.north,0x2020202000000000000010406050200000000000003050906020202020200000a090504050505050200000e0a02040008090502000008050507080000060300000000000000000000030000⟩
def a64 : Packed := ⟨(-236,550),.north,0x2020101020200000000000205030305020000000000020506050301010102020004060906020303030502000a0a0604050606050301000e0a040600090b0603010008050609090000070400000000000000000000030000⟩
def a128 : Packed := ⟨(-230,550),.north,0x2020101020200000000000205030306030001010000020609080402030404020005070d0a020406070702000c0d080505070807040100110e050600090b0603010009060609090000070400000000000000000000030000⟩
def a192 : Packed := ⟨(-238,550),.north,0x2020202000000000202010406050200000000020503050906020202020202060a090504050505050205080e0a020406070704020d0e080505070807040302110e050600090b0604020009060609090000070400000000000000000000030000⟩
def a232 : Packed := ⟨(-236,550),.north,0x2020202000000000202010406050200000000020503050906020202020202060a090504050505050205080e0a020406080905020d0e080505070809080603110e050600090c0707080309060609090000070705020000000000000000040100⟩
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
end TurmiteLean.Highways.Frontier.LLRLRRLLRLRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRLRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRLRLLRLR.blank_if_entry
