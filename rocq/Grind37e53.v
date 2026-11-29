Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 146). *)
Lemma NUM69X68 : 72298476 = 72298478 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
