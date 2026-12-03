Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 1031). *)
Lemma NUM78X1934 : 55843406 = 55843407 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
