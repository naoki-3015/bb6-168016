Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 369). *)
Lemma NUM75X797 : 139949315 = 2 * 1055010 + 137839295.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
