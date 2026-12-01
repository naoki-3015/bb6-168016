Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 423). *)
Lemma NUM75X326 : 89086052 = 2 * 44543024 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
