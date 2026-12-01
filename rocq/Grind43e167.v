Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 249). *)
Lemma NUM75X2006 : 422180660 = S 422180659.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
