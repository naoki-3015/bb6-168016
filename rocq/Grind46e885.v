Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 811). *)
Lemma NUM78X1185 : 162437842 = 162437844 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
