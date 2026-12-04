Require Import Arith Lia.

(* NUM79X factored numeral identities (chunk 8). *)
Lemma NUM79X15 : 32839193990456 = 32839193990458 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
