Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 392). *)
Lemma NUM75X908 : 122250657 = 122250659 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
