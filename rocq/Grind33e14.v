Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 3). *)
Lemma NUM65X4 : 1714721266 = 2 * 335853939 + 1043013388.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
