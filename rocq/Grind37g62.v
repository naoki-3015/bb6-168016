(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69cz. *)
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
               Grind37g61.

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

Lemma CASCADE69cz : forall w,
  hsteps (HB [308009; 54920; 7971; 1207; 666; 40; 14; 5] 454322 1 237975 (repeat (1, 2) 1107200 ++ (484326, 2) :: (1, 1) :: repeat (1, 2) 8237446 ++ (1103530, 2) :: (1, 1) :: repeat (1, 2) 41106489 ++ (74020237, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [308009; 54920; 7971; 1207; 666; 40; 14; 5] 1561522 1 2452375 ((484326, 2) :: (1, 1) :: repeat (1, 2) 8237446 ++ (1103530, 2) :: (1, 1) :: repeat (1, 2) 41106489 ++ (74020237, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  replace 1561522 with (454322 + 1107200)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 2452375 with (237975 + 2 * 1107200)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 3132: M pop12 (1107200,) *)
  apply (pop12 1107200 [308009; 54920; 7971; 1207; 666; 40; 14; 5] 454322 237975 ((484326, 2) :: (1, 1) :: repeat (1, 2) 8237446 ++ (1103530, 2) :: (1, 1) :: repeat (1, 2) 41106489 ++ (74020237, 2) :: (1, 1) :: repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); closearith.
Qed.

(* CASCADE69da: steps 3133-3139 of the CASCADE69 chain. *)
