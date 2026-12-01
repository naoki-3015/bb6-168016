Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 350). *)
Lemma NUM75X742 : 141784915 = 141784917 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
