Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 138). *)
Lemma NUM69X38 : 76004234 = 2 * 1852877 + 72298480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
