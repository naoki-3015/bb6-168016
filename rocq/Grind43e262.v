Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 334). *)
Lemma NUM75X59 : 150955752 = S 150955751.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
