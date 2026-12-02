Require Import Arith Lia.

(* NUM76X factored numeral identities (chunk 268). *)
Lemma NUM76X492 : 127774824 = 127774826 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
