Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 524). *)
Lemma NUM75X590 : 41904322 = S 41904321.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
