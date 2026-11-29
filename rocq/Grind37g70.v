(* ================================================================= *)
(* Phase 69: CASCADE69 segments CASCADE69dh. *)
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
               Grind37s Grind37g69.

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

Lemma CASCADE69dh : forall w,
  hsteps (HB [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212982 1 74020239 (repeat (1, 2) 297317132 ++ (4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1)
         (HB [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 379530114 1 668654503 ((4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1).
Proof.
  intro w.
  rewrite S69rdh1.
  rewrite S69rdh2.
  (* step 3157: M pop12 (297317132,) *)
  apply (pop12 297317132 [42210018; 16474895; 8721771; 2452375; 1561522; 308009; 54920; 7971; 1207; 666; 40; 14; 5] 82212982 74020239 ((4142671114, 2) :: (1, 1) :: repeat (1, 2) 10116407536 ++ (1574823210, 2) :: (1, 1) :: repeat (1, 2) 52629703876 ++ w) 1); exact S69rdh3.
Qed.

(* CASCADE69di: steps 3158-3171 of the CASCADE69 chain. *)
