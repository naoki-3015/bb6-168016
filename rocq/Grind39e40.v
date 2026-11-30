Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 45). *)
Lemma NUM71X147 : 420067288 = S 420067287.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
