(* ================================================================= *)
(* Phase 64: CASCADE64 segments CASCADE64al. *)
(* ================================================================= *)

Require Import List Bool Arith Lia ZArith.
Import ListNotations.
Require Import TM Sections Mirror TokenPass Recoord Era Esc Dev
               Grind Grind2 Grind3 Grind4 Grind5 Grind6 Grind7 Grind8
               Grind9 Grind10 Grind11 Grind12 Grind13 Grind14 Grind15
               Grind16 Grind17 Grind18 Grind19 Grind20 Grind21 Grind22
               Grind23 Grind24 Grind25 Grind26 Grind26a Grind26b
               Grind26c Grind26d Grind26e Grind26f Grind26g Grind27a
               Grind27b Grind27c Grind27d Grind27e Grind27f Grind27g
               Grind32g16.

(* Section equality: componentwise, arithmetic leaves by lia.      *)
Ltac sec_eq :=
  repeat (first [ solve [reflexivity] | solve [lia] | f_equal ]).

(* Closed-numeral arithmetic: literals >= 7426 are parsed as       *)
(* Nat.of_num_uint atoms, which lia cannot relate to variables;    *)
(* for purely closed <= goals the boolean check decides them.      *)
Ltac closearith :=
  first [ lia
        | cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc];
          try (rewrite !Nat.tail_mul_spec); nia ].

Lemma CASCADE64al : forall w,
  hsteps (HB [111515; 59938; 6607; 1105; 569; 33; 19; 0] 195479 1 3 (repeat (1, 2) 681077 ++ (395801, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1)
         (HB [111515; 59938; 6607; 1105; 569; 33; 19; 0] 876556 1 1362157 ((395801, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1).
Proof.
  intro w.
  replace 876556 with (195479 + 681077)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 1362157 with (3 + 2 * 681077)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 1351: M pop12 (681077,) *)
  apply (pop12 681077 [111515; 59938; 6607; 1105; 569; 33; 19; 0] 195479 3 ((395801, 2) :: (1, 1) :: repeat (1, 2) 3292908 ++ (53337170, 2) :: (1, 1) :: repeat (1, 2) 130856035 ++ (580382081, 2) :: (1, 1) :: repeat (1, 2) 1191297120 ++ w) 1); closearith.
Qed.

(* CASCADE64am: steps 1352-1357 of the CASCADE64 chain. *)
