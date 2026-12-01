Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 331). *)
Lemma NUM75X1722 : 151939648 = 151939649 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
