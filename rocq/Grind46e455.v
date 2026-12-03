Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 424). *)
Lemma NUM78X4484 : 1368014607 = 2 * 362533755 + 642947097.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
