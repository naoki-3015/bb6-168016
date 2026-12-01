Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 330). *)
Lemma NUM75X1732 : 151939650 = S 151939649.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
