Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 871). *)
Lemma NUM78X3532 : 106635174 = 2 * 9614924 + 87405326.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
