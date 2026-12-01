Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 247). *)
Lemma NUM75X2002 : 422180660 = 422180661 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
