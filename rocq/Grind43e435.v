Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 490). *)
Lemma NUM75X669 : 56212490 = S 56212489.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
