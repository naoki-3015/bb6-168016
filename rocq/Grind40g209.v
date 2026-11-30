(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72lx. *)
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
               Grind40g208.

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

Lemma CASCADE72lx : forall w,
  hsteps (HB [43557; 5870; 1065; 556; 50; 14; 5] 77886 1 153121 (repeat (1, 2) 363672 ++ (2220037, 2) :: (1, 1) :: repeat (1, 2) 6710726 ++ (1321300, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [43557; 5870; 1065; 556; 50; 14; 5] 441558 1 880465 ((2220037, 2) :: (1, 1) :: repeat (1, 2) 6710726 ++ (1321300, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 441558 with (77886 + 363672)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 880465 with (153121 + 2 * 363672)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 9529: M pop12 (363672,) *)
  apply (pop12 363672 [43557; 5870; 1065; 556; 50; 14; 5] 77886 153121 ((2220037, 2) :: (1, 1) :: repeat (1, 2) 6710726 ++ (1321300, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72ly: steps 9530-9585 of the CASCADE72 chain. *)
