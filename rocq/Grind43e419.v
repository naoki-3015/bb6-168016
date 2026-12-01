Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 476). *)
Lemma NUM75X2193 : 63110956 = 63110958 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
