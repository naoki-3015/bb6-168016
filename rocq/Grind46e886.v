Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 812). *)
Lemma NUM78X1186 : 162437840 = 162437842 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
