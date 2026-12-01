Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 421). *)
Lemma NUM75X336 : 89086053 = S 89086052.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
