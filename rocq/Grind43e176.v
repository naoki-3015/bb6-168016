Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 257). *)
Lemma NUM75X393 : 357664641 = 357664643 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
