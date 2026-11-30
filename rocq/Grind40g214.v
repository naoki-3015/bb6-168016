(* ================================================================= *)
(* Phase 72: CASCADE72 segments CASCADE72mh. *)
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
               Grind40g213.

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

Lemma CASCADE72mh : forall w,
  hsteps (HB [1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1760934 1 459102 (repeat (1, 2) 1 ++ (1, 1) :: repeat (1, 2) 6710726 ++ (1321300, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1)
         (HB [1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1760935 1 459104 ((1, 1) :: repeat (1, 2) 6710726 ++ (1321300, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1).
Proof.
  intro w.
  replace 1760935 with (1760934 + 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 459104 with (459102 + 2 * 1)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 9880: M pop12 (1,) *)
  apply (pop12 1 [1060669; 174239; 104511; 17481; 12514; 2964; 523; 265; 14; 5] 1760934 459102 ((1, 1) :: repeat (1, 2) 6710726 ++ (1321300, 2) :: (1, 1) :: repeat (1, 2) 30366389 ++ (47324647, 2) :: (1, 1) :: repeat (1, 2) 184408056 ++ (686837869, 2) :: (1, 1) :: repeat (1, 2) 2590822304 ++ (200913046, 2) :: (1, 1) :: repeat (1, 2) 11147023757 ++ (41011264838, 2) :: (1, 1) :: repeat (1, 2) 104929788254 ++ (6976011099, 2) :: (1, 1) :: repeat (1, 2) 448515424900 ++ w) 1); closearith.
Qed.

(* CASCADE72mi: steps 9881-9881 of the CASCADE72 chain. *)
