Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 400). *)
Lemma NUM75X1763 : 104024021 = 2 * 1263051 + 101497919.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
