Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 14). *)
Lemma NUM71X172 : 52464894124 = S 52464894123.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
