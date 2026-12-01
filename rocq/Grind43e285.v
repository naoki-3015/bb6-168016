Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 355). *)
Lemma NUM75X753 : 141524719 = 141524721 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
