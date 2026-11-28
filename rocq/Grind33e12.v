Require Import Arith Lia.

(* NUM65X factored numeral identities (chunk 2). *)
Lemma NUM65X3 : 1714721266 = 1714721268 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
