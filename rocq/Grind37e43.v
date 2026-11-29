Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 137). *)
Lemma NUM69X37 : 76004234 = 76004236 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
