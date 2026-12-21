import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLLRLRLLLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-738,361,8,15⟩,0x1f7f7f7fffffffff7f7f7f3f3f3f1e,⟨[.left,.right,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 1023153638
def period : Nat := 280

def a0 : Packed := ⟨(-735,361),.north,0x1010101000000040202030100000806030302010000080606020201000008090502020100000a050302020100000004030202010000000604020201000000060504030100000000060604010000000009060401000000000907050100000000000906010000⟩
def a64 : Packed := ⟨(-737,367),.south,0x1010101010100000103020203010000050302030201000a080303020201000a09070202020100080b0702020201000a050403020201000004040302010000000605030302000000060505050200000000060605020000000009060502000000000907070300000000000908030000⟩
def a128 : Packed := ⟨(-733,369),.north,0x1010101010100000103020203010000050302030201000a080303020201000a09070202020100080b0703030201000a05050503020100000404040303020000060503040502000006050606040200000006080704020000000b080707030000000b09090803000000000a09040100⟩
def a192 : Packed := ⟨(-737,375),.north,0x10100000001030402020200000308060303010000090806060201000a0a0809050201000a0a0a0503020100080c0803030201000a05050503020100000404040303020000060503040502000006050606040200000006080704020000000b080707030000000b09090803000000000a09040100⟩
def a256 : Packed := ⟨(-733,369),.north,0x10101010001030402020301000308060303020100090806060202010a0a0809050202010a0a0a05030202010a0e0803030202010c080605030202010005060503030301000707050505030100070608090503010000070a0905030100000b090808040000000b090a0903000000000a09040100⟩
def a280 : Packed := ⟨(-737,363),.north,0x10101010001030402020301000308060303020100090806060202010a0a0809050202010a0a0a05030202010a0e0904030202010c080606040202010005060605040301000707060606040100070608090604010000070a0907050100000b090809060100000b090a0904010000000a09040100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLLRLRLLLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LRRLLRLRLLLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLLRLRLLLLLLLR.blank_if_entry
