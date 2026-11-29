Require Import Arith Lia.
Require Import Grind37h.
Lemma P69u3885 : 1 <= 668654503.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
