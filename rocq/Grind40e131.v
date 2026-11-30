Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 216). *)
Lemma NUM72X675 : 78435246 = 78435247 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
