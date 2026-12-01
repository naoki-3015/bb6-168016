Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 480). *)
Lemma NUM75X2199 : 63110952 = 63110954 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
