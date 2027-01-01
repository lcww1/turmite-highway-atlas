import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLLRLRLLRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-246,2626,13,10⟩,0xfffffffffffff7fffff7ffb7d83cc0c0,⟨[.left,.right,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left,.left,.right,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 23164952213
def period : Nat := 244

def a0 : Packed := ⟨(-235,2628),.west,0x1010000000000000000000001030301010202020201000000060300060604040503010000000702030908060604020000000000060707060807020102010000000a080007060a0703000100000000000009050708000000000000000000000b03000000000000⟩
def a64 : Packed := ⟨(-239,2632),.east,0x10101010000000001010000000203030301000001030301010203040503010000060300060604040504020000000702040a08060604040200000000070808070807030303010000000b080009090c080300010000000000000a0a0b08000000000000000000000d05000000000000⟩
def a128 : Packed := ⟨(-241,2628),.west,0x101010101010000000001010002050503030301000001030301030706060603010000060300060705040807020000000702040a08060606080400000000070808070909040505010000000b0800090b110a0300010000000000000a0b0e0a000000000000000000000d05000000000000⟩
def a192 : Packed := ⟨(-237,2634),.east,0x201010202020201000001010003060604040503010001030301030908060604020000060300060707060807020102010702040a080707060a0703030100070808070909050708050200000b0800090b110b0300030200000000000a0b0e0a000001010000000000000d05000000000000⟩
def a244 : Packed := ⟨(-237,2630),.west,0x1010000000000000000010101030301010202020201000205060303060604040503010003080702030908060604020000080500060707060807020102010803050a080707060a07030301000a0b08070909050708050200000d0a00090b110b0300030200000000000a0b0e0a000001010000000000000d05000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLLRLRLLRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LRLLLRLRLLRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLLRLRLLRLLRLR.blank_if_entry
