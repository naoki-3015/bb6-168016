Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 290). *)
Lemma NUM76X640 : 109889498 = 109889500 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
