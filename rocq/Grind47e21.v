Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 9). *)
Lemma NUM79X16 : 32839193990454 = 32839193990456 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
