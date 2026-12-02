(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76jk. *)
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
               Grind44g165.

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

Lemma CASCADE76jk : forall w,
  hsteps (HB [47175; 25344; 2825; 477; 325; 50; 14; 5] 31837 1 3 (repeat (1, 2) 157662 ++ (2109112, 2) :: (1, 1) :: repeat (1, 2) 5265362 ++ (8063510, 2) :: (1, 1) :: repeat (1, 2) 45301648 ++ (173231477, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [47175; 25344; 2825; 477; 325; 50; 14; 5] 189499 1 315327 ((2109112, 2) :: (1, 1) :: repeat (1, 2) 5265362 ++ (8063510, 2) :: (1, 1) :: repeat (1, 2) 45301648 ++ (173231477, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  replace 189499 with (31837 + 157662)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 315327 with (3 + 2 * 157662)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 7670: M pop12 (157662,) *)
  apply (pop12 157662 [47175; 25344; 2825; 477; 325; 50; 14; 5] 31837 3 ((2109112, 2) :: (1, 1) :: repeat (1, 2) 5265362 ++ (8063510, 2) :: (1, 1) :: repeat (1, 2) 45301648 ++ (173231477, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76jl: steps 7671-7726 of the CASCADE76 chain. *)
