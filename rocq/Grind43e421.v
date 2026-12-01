Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 478). *)
Lemma NUM75X2202 : 63110956 = S 63110955.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
