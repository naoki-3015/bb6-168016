(* ================================================================= *)
(* Phase 76: CASCADE76 segments CASCADE76jv. *)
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
               Grind44g169.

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

Lemma CASCADE76jv : forall w,
  hsteps (HB [12518; 1604; 185; 122; 20; 0] 23564 1 26007 (repeat (1, 2) 121474 ++ (57522, 2) :: (1, 1) :: repeat (1, 2) 725806 ++ (26840, 2) :: (1, 1) :: repeat (1, 2) 5265362 ++ (8063510, 2) :: (1, 1) :: repeat (1, 2) 45301648 ++ (173231477, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1)
         (HB [12518; 1604; 185; 122; 20; 0] 145038 1 268955 ((57522, 2) :: (1, 1) :: repeat (1, 2) 725806 ++ (26840, 2) :: (1, 1) :: repeat (1, 2) 5265362 ++ (8063510, 2) :: (1, 1) :: repeat (1, 2) 45301648 ++ (173231477, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1).
Proof.
  intro w.
  replace 145038 with (23564 + 121474)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  replace 268955 with (26007 + 2 * 121474)
    by (apply Nat.eqb_eq; vm_compute; reflexivity).
  (* step 8154: M pop12 (121474,) *)
  apply (pop12 121474 [12518; 1604; 185; 122; 20; 0] 23564 26007 ((57522, 2) :: (1, 1) :: repeat (1, 2) 725806 ++ (26840, 2) :: (1, 1) :: repeat (1, 2) 5265362 ++ (8063510, 2) :: (1, 1) :: repeat (1, 2) 45301648 ++ (173231477, 2) :: (1, 1) :: repeat (1, 2) 648181832 ++ (304025063, 2) :: (1, 1) :: repeat (1, 2) 3515365822 ++ (11624950296, 2) :: (1, 1) :: repeat (1, 2) 43001011734 ++ (20077595033, 2) :: (1, 1) :: repeat (1, 2) 239045845246 ++ (245302806833, 2) :: (1, 1) :: repeat (1, 2) 1461530728775 ++ (1654313605995, 2) :: (1, 1) :: repeat (1, 2) 8516349784692 ++ w) 1); closearith.
Qed.

(* CASCADE76jw: steps 8155-8161 of the CASCADE76 chain. *)
