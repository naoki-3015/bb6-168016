Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 394). *)
Lemma NUM75X914 : 122250653 = 122250655 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
