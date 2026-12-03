Require Import Arith Lia.
Require Import Grind46h.
Lemma P78u24100 : 1 <= 928263183.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
