Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 195). *)
Lemma NUM72X269 : 161636691 = 161636693 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
