import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRRLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1142,1987,9,10⟩,0x3fdfeffffffffeff7fbf180,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.right,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(1,1)⟩
def clock : Nat := 35612549781
def period : Nat := 150

def a0 : Packed := ⟨(1145,1988),.east,0x2020202010000000203050404060300020304040505080a00020505050506060c0002050707070606000002050709090909000001060a0a0a0b0d000001050c0d0b000000000100000000000000⟩
def a64 : Packed := ⟨(1149,1994),.east,0x2020202010001010303050404060301040404040505080a01030606060606060c0103060909090706000105090a0a0a0a090001050c0d0b0b0b0d000104070d0e0c000000010200000000000000⟩
def a128 : Packed := ⟨(1143,1994),.west,0x2020202010100000203050404060300020304040505080904020505050506060a0b02050707070606060c02050709090907060001060a0a0a0a0a090001050c0d0b0b0b0d000104070d0e0c000000010200000000000000⟩
def a150 : Packed := ⟨(1146,1989),.east,0x2020202010100000203050404060300020304040505080a04020505050506060c0d02050707070606080e02050709090909080001060a0a0a0b0d0b0001050c0d0b0c0c0e000104070d0e0c000000010200000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a150 22 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a150 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a150 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLRRLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRRLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRRLRLLLLL.blank_if_entry
