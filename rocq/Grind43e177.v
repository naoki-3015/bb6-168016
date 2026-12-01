Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 258). *)
Lemma NUM75X394 : 357664639 = 357664641 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
