Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 349). *)
Lemma NUM75X738 : 141784917 = 141784919 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
