Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 364). *)
Lemma NUM75X772 : 141004325 = 141004327 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
